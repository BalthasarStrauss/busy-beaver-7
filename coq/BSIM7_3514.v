(* BSIM7_3514.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85174525995 ops=26542987 p=12 *)
Lemma bsim_3514_00 : halts (TM_from_str "1RB1LC_0RC---_1RD0LG_1LE0LF_0RF0LD_1LG0LA_0RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26543003). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_17932.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17932) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12028972399331 ops=24182819 p=12 *)
Lemma bsim_17932_00 : halts (TM_from_str "1RB1LF_0RC0RA_1RD1RA_1LE0LA_0LF0LD_0RF0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24182835). vm_cast_no_check (eq_refl (Some true)). Qed.

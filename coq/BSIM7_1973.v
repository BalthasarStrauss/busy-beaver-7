(* BSIM7_1973.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1973) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=129085028029395 ops=28542772 p=12 *)
Lemma bsim_1973_00 : halts (TM_from_str "1RB1RD_1LC0LG_0RA0LB_1LE0RA_---1LF_1RA1LB_1LE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28542788). vm_cast_no_check (eq_refl (Some true)). Qed.

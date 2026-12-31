(* BSIM7_18073.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18073) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20018188304975 ops=20717306 p=12 *)
Lemma bsim_18073_00 : halts (TM_from_str "1RB1RE_1LC1RD_1LA0LB_0RB1RD_---0LF_1RB0LG_1LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20717322). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_2148.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2148) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57746905890 ops=30417335 p=8 *)
Lemma bsim_2148_00 : halts (TM_from_str "1RB1LF_0RC0RA_1RD0RG_1LE0LA_1RB1LD_1RE0LB_1RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30417351). vm_cast_no_check (eq_refl (Some true)). Qed.

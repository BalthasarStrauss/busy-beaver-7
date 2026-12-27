(* BSIM7_4089.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4089) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57746905890 ops=30417335 p=8 *)
Lemma bsim_4089_00 : halts (TM_from_str "1RB1LD_0RC0RE_1RD0RG_1LA0LE_1RB1LF_1RA0LB_1RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30417351). vm_cast_no_check (eq_refl (Some true)). Qed.

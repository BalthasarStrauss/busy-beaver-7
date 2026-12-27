(* BSIM7_8433.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8433) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67785767749223 ops=39749795 p=12 *)
Lemma bsim_8433_00 : halts (TM_from_str "1RB1LE_0LC0RD_1LA1LD_0RA1LA_1LF0LG_0LB---_1LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39749811). vm_cast_no_check (eq_refl (Some true)). Qed.

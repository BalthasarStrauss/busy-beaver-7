(* BSIM7_1982.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1982) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3377844669380 ops=8004095 p=12 *)
Lemma bsim_1982_00 : halts (TM_from_str "1RB0LE_1LB0LC_0LD0RG_1LE0RB_1LF1LA_1LG---_1RC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8004111). vm_cast_no_check (eq_refl (Some true)). Qed.

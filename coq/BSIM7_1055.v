(* BSIM7_1055.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1055) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=950151217195596 ops=90823849 p=8 *)
Lemma bsim_1055_00 : halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_1LB0RF_1LC0RG_1LB0RG_0LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 90823865). vm_cast_no_check (eq_refl (Some true)). Qed.

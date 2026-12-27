(* BSIM7_6065.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6065) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=188330646112184 ops=37441287 p=12 *)
Lemma bsim_6065_00 : halts (TM_from_str "1RB1LF_1RC1LD_0LB1LE_0LA1LD_---1RA_1LG1RF_1LC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37441303). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_6158.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6158) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54867063534 ops=94404598 p=4 *)
Lemma bsim_6158_00 : halts (TM_from_str "1RB1RA_1RC---_1LD1RC_0LA0LE_1LG1RF_0RE0RA_0LD0LG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 94404614). vm_cast_no_check (eq_refl (Some true)). Qed.

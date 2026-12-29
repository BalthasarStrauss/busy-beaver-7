(* BSIM7_11753.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11753) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8688680478247 ops=28429144 p=12 *)
Lemma bsim_11753_00 : halts (TM_from_str "1RB---_1RC0RD_1LD0RF_1RB0LE_1LD1LC_1RG1RA_1RD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28429160). vm_cast_no_check (eq_refl (Some true)). Qed.

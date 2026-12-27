(* BSIM7_3838.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3838) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24718644974360 ops=27575360 p=12 *)
Lemma bsim_3838_00 : halts (TM_from_str "1RB1LC_1RC0RF_1LD0RG_1RE0RD_1LA0LE_0LG---_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27575376). vm_cast_no_check (eq_refl (Some true)). Qed.

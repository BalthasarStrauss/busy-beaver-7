(* BSIM7_4505.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4505) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60214014915540 ops=20098311 p=9 *)
Lemma bsim_4505_00 : halts (TM_from_str "1RB0RE_0RC---_0LD0LE_1LE0LD_1LF1LD_1RG1RF_1LG0RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20098327). vm_cast_no_check (eq_refl (Some true)). Qed.

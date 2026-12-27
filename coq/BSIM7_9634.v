(* BSIM7_9634.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9634) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77517179036 ops=26164662 p=12 *)
Lemma bsim_9634_00 : halts (TM_from_str "1RB1RF_1RC0RE_1LD1LC_1RA1LE_1LB0LD_1RG0RA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164678). vm_cast_no_check (eq_refl (Some true)). Qed.

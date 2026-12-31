(* BSIM7_18584.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18584) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32104995185121 ops=23657648 p=10 *)
Lemma bsim_18584_00 : halts (TM_from_str "1RB0LD_1RC0LE_1RD0RF_1LA1LD_---1RF_1RB1RG_0RE0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23657664). vm_cast_no_check (eq_refl (Some true)). Qed.

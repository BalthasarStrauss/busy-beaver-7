(* BSIM7_9585.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9585) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12046849003663 ops=22090276 p=12 *)
Lemma bsim_9585_00 : halts (TM_from_str "1RB0LD_1RC1LE_1LD1RE_1LA0LA_1LF0RF_1RG1LF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22090292). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_18415.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18415) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71834891804122 ops=20194816 p=12 *)
Lemma bsim_18415_00 : halts (TM_from_str "1RB0LC_1RC0RG_0RD0RF_1LE0LF_1LA0RE_0LE---_0RD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20194832). vm_cast_no_check (eq_refl (Some true)). Qed.

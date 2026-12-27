(* BSIM7_6588.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6588) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74054356596430 ops=34268608 p=12 *)
Lemma bsim_6588_00 : halts (TM_from_str "1RB0LC_0RC1RG_1RD0RE_1LE0RF_0LA0LE_0RE1LA_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34268624). vm_cast_no_check (eq_refl (Some true)). Qed.

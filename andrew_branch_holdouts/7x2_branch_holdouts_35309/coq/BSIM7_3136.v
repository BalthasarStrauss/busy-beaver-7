(* BSIM7_3136.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3136) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36136558806 ops=26166763 p=12 *)
Lemma bsim_3136_00 : halts (TM_from_str "1RB0LG_1RC1RA_1RD---_0LE0RE_1RF1LE_0LC1RA_0RC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166779). vm_cast_no_check (eq_refl (Some true)). Qed.

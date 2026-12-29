(* BSIM7_14931.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14931) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46385890603459 ops=20930760 p=12 *)
Lemma bsim_14931_00 : halts (TM_from_str "1RB0LE_1RC1RG_1LD1LF_0LA0RE_1LA1LC_---0LG_1RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20930776). vm_cast_no_check (eq_refl (Some true)). Qed.

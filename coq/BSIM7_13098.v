(* BSIM7_13098.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13098) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89469933249 ops=38595040 p=12 *)
Lemma bsim_13098_00 : halts (TM_from_str "1RB1LC_0LA1RD_1LA0LE_1RG1RE_1RB1RF_0RE1LG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38595056). vm_cast_no_check (eq_refl (Some true)). Qed.

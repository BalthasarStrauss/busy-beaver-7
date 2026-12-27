(* BSIM7_8298.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8298) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=250261637226957 ops=38994058 p=10 *)
Lemma bsim_8298_00 : halts (TM_from_str "1RB0LA_1RC0RC_1LD1RG_1LA0RE_---0RF_0LD1RE_1RA0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38994074). vm_cast_no_check (eq_refl (Some true)). Qed.

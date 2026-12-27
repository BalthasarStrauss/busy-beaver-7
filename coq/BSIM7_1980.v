(* BSIM7_1980.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1980) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54560616591538 ops=28666545 p=8 *)
Lemma bsim_1980_00 : halts (TM_from_str "1RB1RG_0RC0RF_1LD0RC_1LE---_1RA0LE_0RE1RA_1RD0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28666561). vm_cast_no_check (eq_refl (Some true)). Qed.

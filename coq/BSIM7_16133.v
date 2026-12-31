(* BSIM7_16133.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16133) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17352397164615 ops=20334725 p=10 *)
Lemma bsim_16133_00 : halts (TM_from_str "1RB1RF_1RC0RE_1RD---_1LE1LD_1RF0LD_1RD1RG_1RF0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20334741). vm_cast_no_check (eq_refl (Some true)). Qed.

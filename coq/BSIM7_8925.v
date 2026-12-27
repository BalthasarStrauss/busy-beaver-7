(* BSIM7_8925.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8925) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73910857635701 ops=41078458 p=10 *)
Lemma bsim_8925_00 : halts (TM_from_str "1RB---_0RC0RA_1LD1RF_1LE0LD_1RG0RF_1RE0LC_1RB0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 41078474). vm_cast_no_check (eq_refl (Some true)). Qed.

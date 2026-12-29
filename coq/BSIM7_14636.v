(* BSIM7_14636.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14636) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56527913239400 ops=25567285 p=12 *)
Lemma bsim_14636_00 : halts (TM_from_str "1RB1RF_1RC1RG_0RD---_1LE1LD_1LA0RA_0LE0LD_1LG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25567301). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_14528.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14528) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54975722956419 ops=24439741 p=12 *)
Lemma bsim_14528_00 : halts (TM_from_str "1RB1LE_1LC1RF_0RG1LD_0RA1RG_1LA0LA_0RB1RC_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24439757). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_9982.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9982) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=252811240710288 ops=43715672 p=10 *)
Lemma bsim_9982_00 : halts (TM_from_str "1RB1RF_1LC0RB_1RA0LD_0LE1RB_1LA1LG_1RB0LA_---1LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 43715688). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_15622.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117391407374905 ops=26857995 p=10 *)
Lemma bsim_15622_00 : halts (TM_from_str "1RB0LG_1RC0RE_1LD0RF_0LA1LE_0RA0LC_0RE---_1LA1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26858011). vm_cast_no_check (eq_refl (Some true)). Qed.

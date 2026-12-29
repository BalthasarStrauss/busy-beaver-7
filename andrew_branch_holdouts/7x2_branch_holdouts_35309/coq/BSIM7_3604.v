(* BSIM7_3604.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3604) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45673928382153 ops=31463192 p=12 *)
Lemma bsim_3604_00 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0LE_0LA1LD_---0RA_1LD1LG_0LC0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31463208). vm_cast_no_check (eq_refl (Some true)). Qed.

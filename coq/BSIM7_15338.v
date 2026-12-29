(* BSIM7_15338.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15338) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98592930372492 ops=25048731 p=12 *)
Lemma bsim_15338_00 : halts (TM_from_str "1RB---_0RC0RF_1LC1RD_0RE0LD_0LF1LG_1LD0RA_1RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25048747). vm_cast_no_check (eq_refl (Some true)). Qed.

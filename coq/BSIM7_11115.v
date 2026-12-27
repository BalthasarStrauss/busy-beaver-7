(* BSIM7_11115.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11115) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=241174200584745 ops=35103396 p=12 *)
Lemma bsim_11115_00 : halts (TM_from_str "1RB1RA_1RC0RE_1LD0LC_1LA1LC_---0RF_1RG0RG_1RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35103412). vm_cast_no_check (eq_refl (Some true)). Qed.

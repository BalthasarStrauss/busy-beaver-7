(* BSIM7_16671.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16671) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103579510471104 ops=22783556 p=12 *)
Lemma bsim_16671_00 : halts (TM_from_str "1RB0RD_1LC1RG_0RF0LD_0LE0LA_1RC0LC_1RA0RE_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22783572). vm_cast_no_check (eq_refl (Some true)). Qed.

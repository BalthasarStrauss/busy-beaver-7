(* BSIM7_15762.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15762) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33077516063807 ops=20364364 p=12 *)
Lemma bsim_15762_00 : halts (TM_from_str "1RB0RE_0RC0RG_0LD1RC_1LE0RD_0LF0LC_1LA0LD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20364380). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_1983.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1983) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=314653192452 ops=28681373 p=8 *)
Lemma bsim_1983_00 : halts (TM_from_str "1RB0RG_1RC0RB_1LD1RA_0LE0LD_1RE1LF_1RE0RC_0RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28681389). vm_cast_no_check (eq_refl (Some true)). Qed.

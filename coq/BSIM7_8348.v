(* BSIM7_8348.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8348) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=292635731627 ops=39186572 p=12 *)
Lemma bsim_8348_00 : halts (TM_from_str "1RB0LB_1LC1RA_1LF0LD_0RE0RF_1LB1LG_1RD1RE_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39186588). vm_cast_no_check (eq_refl (Some true)). Qed.

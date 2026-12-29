(* BSIM7_760.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 760) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43774092889 ops=31304677 p=12 *)
Lemma bsim_760_00 : halts (TM_from_str "1RB1RC_1LC0LD_0RA1LB_1LE1RC_1RF0LD_1LG1RE_---1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31304693). vm_cast_no_check (eq_refl (Some true)). Qed.

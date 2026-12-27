(* BSIM7_8190.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8190) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101372058140 ops=38296121 p=12 *)
Lemma bsim_8190_00 : halts (TM_from_str "1RB1RC_1LC---_0RE0LD_1RE0LF_1RA1RD_1LG1RB_1RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38296137). vm_cast_no_check (eq_refl (Some true)). Qed.

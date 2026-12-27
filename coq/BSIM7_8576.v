(* BSIM7_8576.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8576) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30423993038223 ops=27374294 p=12 *)
Lemma bsim_8576_00 : halts (TM_from_str "1RB---_0RC0RE_0RD0RA_1RE0LF_1LF1RC_1RC0LG_1LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27374310). vm_cast_no_check (eq_refl (Some true)). Qed.

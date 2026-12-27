(* BSIM7_9916.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9916) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98870075041078 ops=43329423 p=12 *)
Lemma bsim_9916_00 : halts (TM_from_str "1RB1LF_0RC0RE_1RD0LA_1RE1RB_1LC1RG_0LE0LF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43329439). vm_cast_no_check (eq_refl (Some true)). Qed.

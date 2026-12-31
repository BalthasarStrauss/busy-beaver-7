(* BSIM7_17941.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17941) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51028410265 ops=21111688 p=12 *)
Lemma bsim_17941_00 : halts (TM_from_str "1RB0LD_0LC1RD_1LF1LD_1RB0RE_1RG1RC_1LA0LC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21111704). vm_cast_no_check (eq_refl (Some true)). Qed.

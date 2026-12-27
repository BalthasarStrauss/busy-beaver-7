(* BSIM7_9000.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9000) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=321344253841418 ops=41340029 p=6 *)
Lemma bsim_9000_00 : halts (TM_from_str "1RB0RE_1RC0LB_1RD1LD_0LE1RG_0LA0RF_1LF1LB_---1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 41340045). vm_cast_no_check (eq_refl (Some true)). Qed.

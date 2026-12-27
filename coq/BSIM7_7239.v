(* BSIM7_7239.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7239) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45498629866 ops=22960985 p=12 *)
Lemma bsim_7239_00 : halts (TM_from_str "1RB0RC_0RC1RG_1RD1RE_0LC1RA_1LE0LF_1LC1LD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22961001). vm_cast_no_check (eq_refl (Some true)). Qed.

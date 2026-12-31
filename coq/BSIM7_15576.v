(* BSIM7_15576.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15576) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50177272134109 ops=24529703 p=12 *)
Lemma bsim_15576_00 : halts (TM_from_str "1RB0LC_0RC0RG_1LD0LG_1LE0LD_0RF0RA_1RA0LG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24529719). vm_cast_no_check (eq_refl (Some true)). Qed.

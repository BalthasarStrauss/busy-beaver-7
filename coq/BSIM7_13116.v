(* BSIM7_13116.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13116) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23096178942129 ops=20994840 p=10 *)
Lemma bsim_13116_00 : halts (TM_from_str "1RB0RG_0RC0LC_1LD1RF_0LE0LD_1RA1LD_1RE---_0RE1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20994856). vm_cast_no_check (eq_refl (Some true)). Qed.

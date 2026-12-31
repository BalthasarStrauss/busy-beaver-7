(* BSIM7_16622.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70343375041682 ops=22500631 p=12 *)
Lemma bsim_16622_00 : halts (TM_from_str "1RB1LC_1RC0RE_1LA0RD_1LC0LD_---1RF_0RG1RG_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22500647). vm_cast_no_check (eq_refl (Some true)). Qed.

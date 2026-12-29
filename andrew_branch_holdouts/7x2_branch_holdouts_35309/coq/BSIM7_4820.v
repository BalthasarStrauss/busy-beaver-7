(* BSIM7_4820.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4820) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=1371489689 ops=36518106 p=10 *)
Lemma bsim_4820_00 : ~ halts (TM_from_str "1RB1LG_1LC1RF_1LF1RD_1LE0LC_1LA0LD_1RB0RB_---1RA") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 36518122). vm_cast_no_check (eq_refl (Some false)). Qed.

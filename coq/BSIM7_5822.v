(* BSIM7_5822.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5822) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19153974378794 ops=32963183 p=12 *)
Lemma bsim_5822_00 : halts (TM_from_str "1RB1RF_1LC1RA_---1LD_1LE1LC_1LA1LG_1RA0RA_0LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32963199). vm_cast_no_check (eq_refl (Some true)). Qed.

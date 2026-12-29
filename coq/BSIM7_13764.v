(* BSIM7_13764.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13764) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17570256810 ops=21440255 p=8 *)
Lemma bsim_13764_00 : halts (TM_from_str "1RB0LG_0LC1RE_0LD1LD_1LA1LC_1LE1RF_1RE1RA_---0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21440271). vm_cast_no_check (eq_refl (Some true)). Qed.

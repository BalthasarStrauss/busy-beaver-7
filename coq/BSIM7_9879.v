(* BSIM7_9879.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9879) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=132850805616273 ops=43247572 p=6 *)
Lemma bsim_9879_00 : halts (TM_from_str "1RB0LC_1LA1LD_0LB0LD_1RG1RE_0RD1RF_1RB---_1LA0RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 43247588). vm_cast_no_check (eq_refl (Some true)). Qed.

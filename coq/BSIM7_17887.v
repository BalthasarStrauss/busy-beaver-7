(* BSIM7_17887.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17887) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31293321806249 ops=25091146 p=12 *)
Lemma bsim_17887_00 : halts (TM_from_str "1RB0LA_1LC1RD_1RF1LA_0RC1RE_0RC0RG_1RA0RD_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25091162). vm_cast_no_check (eq_refl (Some true)). Qed.

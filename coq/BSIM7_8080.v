(* BSIM7_8080.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8080) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44021067406692 ops=32965250 p=10 *)
Lemma bsim_8080_00 : halts (TM_from_str "1RB1LG_1LC1LD_---1LD_1LE0LA_1RF1RE_0LB0RE_0LC1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32965266). vm_cast_no_check (eq_refl (Some true)). Qed.

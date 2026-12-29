(* BSIM7_12590.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12590) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=389616015539 ops=40766058 p=6 *)
Lemma bsim_12590_00 : halts (TM_from_str "1RB0LB_1LC1RD_0LD0LC_1RE1RG_0RF0LE_1RA0LD_1LE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 40766074). vm_cast_no_check (eq_refl (Some true)). Qed.

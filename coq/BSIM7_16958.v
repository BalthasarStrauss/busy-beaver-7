(* BSIM7_16958.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16958) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29451317366 ops=23443343 p=12 *)
Lemma bsim_16958_00 : halts (TM_from_str "1RB1LC_0LA1RG_0LD1LA_1RE0LC_1RF---_1LC0RD_0RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23443359). vm_cast_no_check (eq_refl (Some true)). Qed.

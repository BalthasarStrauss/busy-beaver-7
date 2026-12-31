(* BSIM7_16992.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16992) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26250242415413 ops=22078074 p=9 *)
Lemma bsim_16992_00 : halts (TM_from_str "1RB0LE_1RC0RG_1RD0RB_1LE1RB_---0LF_1LG1LF_0LA1RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22078090). vm_cast_no_check (eq_refl (Some true)). Qed.

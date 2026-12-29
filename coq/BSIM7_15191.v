(* BSIM7_15191.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15191) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42741362776996 ops=26271601 p=12 *)
Lemma bsim_15191_00 : halts (TM_from_str "1RB1LF_1LC0RE_0LD1LB_1LA1LF_0RF0RE_0LA0RG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26271617). vm_cast_no_check (eq_refl (Some true)). Qed.

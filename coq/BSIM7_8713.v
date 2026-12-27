(* BSIM7_8713.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8713) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=245731660068976 ops=40470278 p=12 *)
Lemma bsim_8713_00 : halts (TM_from_str "1RB---_1LC1RB_0LE1RD_1LB0RB_1RF0LD_1LG1LD_0LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40470294). vm_cast_no_check (eq_refl (Some true)). Qed.

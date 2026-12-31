(* BSIM7_15798.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15798) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301652668331 ops=24826835 p=12 *)
Lemma bsim_15798_00 : halts (TM_from_str "1RB1LD_1RC0LF_0LD0LE_0RE1RD_1RF0RA_1LB1RG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.

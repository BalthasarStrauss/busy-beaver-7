(* BSIM7_3278.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=214750592534889 ops=35047513 p=10 *)
Lemma bsim_3278_00 : halts (TM_from_str "1RB0LC_1RC0RD_1LA0LC_1RE1RG_1RF0RE_0RB0RA_1RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35047529). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BSIM7_9306.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9306) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84098568768906 ops=41727430 p=12 *)
Lemma bsim_9306_00 : halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_1RG1RE_1RC0RF_1RD1RF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41727446). vm_cast_no_check (eq_refl (Some true)). Qed.

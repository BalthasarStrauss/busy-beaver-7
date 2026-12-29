(* BSIM7_12941.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12941) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84098583561476 ops=41727430 p=12 *)
Lemma bsim_12941_00 : halts (TM_from_str "1RB1LC_1LA0LD_1LA0LA_1RE1RD_1RG1RF_1RC0RD_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41727446). vm_cast_no_check (eq_refl (Some true)). Qed.

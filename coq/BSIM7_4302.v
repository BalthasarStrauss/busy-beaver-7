(* BSIM7_4302.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4302) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73559414699798 ops=24243226 p=12 *)
Lemma bsim_4302_00 : halts (TM_from_str "1RB1RE_1LB1LC_1RD0LE_0LE1LA_1RF0LD_0RG---_0RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24243242). vm_cast_no_check (eq_refl (Some true)). Qed.

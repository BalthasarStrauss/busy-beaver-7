(* BSIM7_1182.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1182) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=280047000352203 ops=22130183 p=12 *)
Lemma bsim_1182_00 : halts (TM_from_str "1RB1LD_1RC0RG_0LA1RE_1RF1LC_0RF1LA_---1RG_0RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22130199). vm_cast_no_check (eq_refl (Some true)). Qed.
